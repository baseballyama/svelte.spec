<script>
	import Child from './Child.svelte';
	let c = $state('red');
	/** @type {string | null} */
	let n = $state(null);
</script>

<button onclick={() => { c = 'blue'; n = 'x'; }}>a</button>
<button onclick={() => { c = ''; n = undefined; }}>b</button>
<Child --color={c} --n={n} />
