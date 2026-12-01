<script>
	let { name } = $props();
	console.log(`${name} script`);
	$effect.pre(() => console.log(`${name} pre`));
	$effect(() => console.log(`${name} effect`));
	const log = (v) => (console.log(`${name} template`), v);
</script>

<p>{log(name)}</p>
