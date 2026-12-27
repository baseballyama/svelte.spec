<script>
	import { api } from './data.js';

	let { p = $bindable(), q = $bindable(), r = $bindable(), s = $bindable() } = $props();
	api.assign = [(v) => (p = v), (v) => (q = v), (v) => (r = v), (v) => (s = v)];
	api.read = () => [p, q, r, s];
</script>
