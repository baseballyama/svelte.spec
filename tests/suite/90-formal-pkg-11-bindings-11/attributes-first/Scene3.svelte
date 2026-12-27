<script>
	import { acts } from './state.js';
	let v = $state(false);
	let s = $state({ title: 't', indeterminate: true });
	acts.vars = () => ({ v });
	acts.replace = () => (s = { title: 'u', indeterminate: false });
	acts.again = () => (s = { title: 'u', indeterminate: true });
</script>

<input data-el type="checkbox" bind:indeterminate={v} {...s} />
