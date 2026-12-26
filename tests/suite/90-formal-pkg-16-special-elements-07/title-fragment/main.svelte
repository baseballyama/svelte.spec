<script>
	import Root from './Root.svelte';
	const values = { a: 1, b: 2, c: true, d: 3 };
	/** Every evaluation of an expression of the template is logged. */
	const v = (name) => {
		console.log(name);
		return values[name];
	};
</script>

<Root {v} />
