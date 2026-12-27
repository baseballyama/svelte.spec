<script>
	import { acts } from './state.js';
	let v = $state(false);
	let s = $state({ title: 't', checked: true });
	acts.vars = () => ({ v });
	acts.replace = () => (s = { title: 't', checked: false });
	acts.again = () => (s = { title: 't', checked: true });
</script>

<input data-el type="checkbox" bind:checked={v} {...s} />
