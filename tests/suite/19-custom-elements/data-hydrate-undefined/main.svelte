<script>
	let { value } = $props();
	const v = value();
	const spread = { foo: v };
</script>

<x-undefined-hydrate foo={v}></x-undefined-hydrate>
<x-undefined-hydrate {...spread}></x-undefined-hydrate>
<p foo={v}></p>
