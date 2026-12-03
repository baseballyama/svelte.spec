<script>
	import { flushSync } from 'svelte';
	let s = $state(0);
	function go() {
		$effect.root(() => {
			$effect.pre(() => {
				if (s < 3) s = s + 1;
			});
			$effect(() => {
				console.log('reader ' + s);
				flushSync();
			});
		});
		flushSync();
		console.log('after ' + s);
	}
</script>

<button onclick={go}>go</button>
