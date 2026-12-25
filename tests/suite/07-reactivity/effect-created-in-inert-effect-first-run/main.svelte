<script>
	import { flushSync } from 'svelte';

	let show = $state(true);
	let go = $state(false);
	let count = $state(0);

	function setup() {
		$effect(() => {
			if (!go) return;
			show = false;
			flushSync();
			$effect.pre(() => {
				console.log(`pre ${count}`);
			});
			$effect(() => {
				console.log(`user ${count}`);
			});
		});
		return '';
	}
	function fade() {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

{#if show}<p out:fade>{setup()}</p>{/if}
<button onclick={() => (go = true)}>go</button>
<button onclick={() => count++}>count</button>
