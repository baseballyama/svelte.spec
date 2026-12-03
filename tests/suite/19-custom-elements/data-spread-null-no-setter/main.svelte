<script>
	let props = $state({ foo: 'a' });
</script>

<ce-t-spread-null {...props}></ce-t-spread-null>
<button onclick={() => (props = { foo: null })}>null</button>
