<script>
	import { h, s } from './page.svelte.js';
</script>

<svelte:element this={s.v[2] ? 'audio' : 'div'} data-k="7" {...{ onplay: s.v[1] ? h(19) : null, onping: h(20) }} {...{ onplay: !s.v[0] ? h(21) : null }}></svelte:element>
<svelte:document onping={h(22)} onwheel={h(23)} />
