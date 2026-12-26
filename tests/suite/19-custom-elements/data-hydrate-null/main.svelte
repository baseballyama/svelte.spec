<script>
	let { value } = $props();
	const v = value();
	const spread = { foo: v };
</script>

<x-null-hydrate foo={v}></x-null-hydrate>
<x-null-hydrate {...spread}></x-null-hydrate>
