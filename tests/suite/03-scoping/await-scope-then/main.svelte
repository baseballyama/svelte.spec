<script>
	let p = Promise.resolve('value');
	let v = 'outer';
</script>

{#await p}
	<p>pending {typeof p} {v}</p>
{:then v}
	<p>{v}</p>
{/await}

<p>{v}</p>
