<script>
	import Child from './Child.svelte';
	let a = NaN;
	let s = 'x';
</script>

<Child v={a} />
<Child v={s} />
<button on:click={() => { a = NaN; s = 'x'; }}>same</button>
<button on:click={() => (a = 1)}>other</button>
