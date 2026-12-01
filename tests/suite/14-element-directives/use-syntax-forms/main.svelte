<script>
	let x = $state(1);
	let tag = $state('div');
	const a = () => {};
	const o = { b: { c: () => {} } };
</script>

<div use:a></div>
<div use:a={x}></div>
<div use:a="{x}"></div>
<div use:a='{x}'></div>
<div use:a = {x}></div>
<div use:o.b.c={x}></div>
<div use:o?.b.c></div>
<div use:a|x|y={x}></div>
<div use:a use:a></div>
<svelte:element this={tag} use:a={x} />
<svelte:window use:a />
<svelte:document use:a />
<svelte:body use:a />
