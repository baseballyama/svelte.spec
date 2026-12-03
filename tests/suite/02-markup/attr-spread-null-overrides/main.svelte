<script>
	let { id = undefined } = $props();
</script>

<input placeholder="foo" {...{ placeholder: null }} />
<div title="a" {...{ title: undefined }}></div>
<div {id} {...{}}></div>
<input {...{ foo: null }} readonly={false} required={false} disabled={null} />
