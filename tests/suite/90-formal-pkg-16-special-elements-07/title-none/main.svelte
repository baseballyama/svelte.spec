<script>
	import Root from './Root.svelte';
	const values = { a: 'A', e: '' };
	/** Every evaluation of an expression of the template is logged. */
	const v = (name) => {
		console.log(name);
		return values[name];
	};
</script>

<Root {v} />
