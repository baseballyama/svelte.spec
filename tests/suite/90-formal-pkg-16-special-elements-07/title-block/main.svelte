<script>
	import Root from './Root.svelte';
	const values = { a: '!', c: false, l: [3, 1, 2] };
	/** Every evaluation of an expression of the template is logged. */
	const v = (name) => {
		console.log(name);
		return values[name];
	};
</script>

<Root {v} />
