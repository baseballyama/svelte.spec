<script>
	import { script } from './run.js';
	import { v } from './values.svelte.js';
	script('root');
</script>

<p id={v.a} title={v.b} lang={v.c} role="note">{v.a}</p><a href={v.a} data-n={v.n} data-b={v.f}></a><button disabled={v.f} title={v.n}></button><button disabled={v.g} title={v.d}></button>
