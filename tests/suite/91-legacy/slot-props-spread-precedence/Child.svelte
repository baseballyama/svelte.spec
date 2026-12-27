<script>
	let first = { a: 'first a', b: 'first b' };
	let second = { b: 'second b' };
</script>

<slot a="attribute a" {...first} {...second} b="attribute b" c="attribute c" />
<button on:click={() => { first = {}; second = {}; }}>clear</button>
