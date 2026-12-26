<script>
	import { h, s } from './page.svelte.js';
	import C3 from './C3.svelte';
</script>

<input data-k="1" type="checkbox" onchange={h(1)} bind:checked={s.v[2]} />
<C3 />
