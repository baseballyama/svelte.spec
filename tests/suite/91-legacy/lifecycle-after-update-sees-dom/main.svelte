<script>
	import { afterUpdate } from 'svelte';
	let value = 'hello!';
	let a;
	let b;
	afterUpdate(() => {
		b.textContent = a.textContent;
	});
</script>

<p bind:this={a}>{value}</p>
<p bind:this={b}></p>
<button on:click={() => (value = 'goodbye!')}>x</button>
