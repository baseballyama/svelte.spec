<script>
	import './define.js';
	let props = $state.raw({ defaultValue: 'a', defaultChecked: 'b', other: 'c' });
</script>

<ce-t-spread-default {...props}></ce-t-spread-default>
<ce-t-spread-default-undefined {...props}></ce-t-spread-default-undefined>
<button onclick={() => (props = { defaultValue: null })}>change</button>
