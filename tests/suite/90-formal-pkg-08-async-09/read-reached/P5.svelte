<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{(api.load(r, 0) === 1)}{#await api.load(r, 0)}pending{:then x1}{x1}{/await}{#await 7}{:then x1}{x1}{/await}
