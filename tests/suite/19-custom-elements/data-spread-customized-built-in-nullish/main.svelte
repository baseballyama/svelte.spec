<script>
	import './define.js';
	let props = $state.raw({ foo: 1 });
</script>

<button is="ce-t-spread-nullish-button" {...props}></button>
<input type="button" onclick={() => (props = {})} />
<input type="button" onclick={() => (props = { foo: 2 })} />
<input type="button" onclick={() => (props = { foo: undefined })} />
