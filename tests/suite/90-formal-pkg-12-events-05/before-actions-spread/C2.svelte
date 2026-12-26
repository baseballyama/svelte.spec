<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<div data-k="3" {...{ onclick: h(5, 'stop'), onfocus: h(6) }} use:run={fires('focus', false)} {@attach fires('click', true)}></div>
