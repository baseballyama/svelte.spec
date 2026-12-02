<script>
	import Comp from './Comp.svelte';
	let val1 = '1';
	let val2 = '2';
</script>

<Comp id="1" value={val1} />
<Comp id="2" value={val2} />
<button on:click={() => (val1 += 'x')}>one</button>
<button on:click={() => (val2 += 'x')}>two</button>
