<script>
	import { untrack } from 'svelte';
	let a = $state(0);
	let c = $state(0);
	$effect(() => {
		try {
			untrack(() => {
				a;
				throw new Error('x');
			});
		} catch (e) {
			console.log('caught ' + e.message);
		}
		console.log('effect ' + c);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => c++}>c</button>
