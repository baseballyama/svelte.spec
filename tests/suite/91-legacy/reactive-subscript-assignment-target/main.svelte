<script>
	let foo = {};
	let bar;
	$: if (bar) {
		foo[bar] = true;
	}
</script>

<button on:click={() => (bar = 'hello')}>hello</button>
<button on:click={() => (bar = 'world')}>world</button>
<button on:click={() => (bar = false)}>off</button>
<p>{JSON.stringify(foo)}</p>
