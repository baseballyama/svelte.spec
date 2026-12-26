<script>
	import { untrack } from 'svelte';
	let s = $state(1);
	const d = $derived(s);
	$effect(() => {
		console.log('effect ' + d);
	});
	function plain() {
		s = 2;
		s = 1;
	}
	function read() {
		s = 2;
		untrack(() => d);
		s = 1;
	}
	function fresh() {
		untrack(() => d);
	}
</script>

<button onclick={plain}>plain</button>
<button onclick={read}>read</button>
<button onclick={fresh}>fresh</button>
