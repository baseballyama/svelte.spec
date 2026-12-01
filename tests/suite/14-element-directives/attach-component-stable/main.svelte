<script>
	import Child from './Child.svelte';
	let count = $state(0);
	let label = $state('x');
	function make(l) {
		return () => {
			console.log('up', l);
			return () => console.log('down', l);
		};
	}
</script>

<button onclick={() => count++}>count</button>
<Child data-count={count} {@attach make(label)} />
<Child data-count={count} {@attach () => { console.log('inline up'); return () => console.log('inline down'); }} />
