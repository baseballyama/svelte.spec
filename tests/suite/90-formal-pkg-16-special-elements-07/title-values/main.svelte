<script>
	import Root from './Root.svelte';
	const values = { t: '</title><b>&amp;', u: undefined, z: null, n: 0, b: false };
	/** Every evaluation of an expression of the template is logged. */
	const v = (name) => {
		console.log(name);
		return values[name];
	};
</script>

<Root {v} />
