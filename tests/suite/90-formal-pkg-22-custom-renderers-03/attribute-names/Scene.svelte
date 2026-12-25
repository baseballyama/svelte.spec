<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let t = $derived(state.t);
	let o = $derived(state.o);
</script>
<box fooBar={v} FOO="x" aria-Label={v} data-Foo viewBox="0 0" xlink:href={v} tabIndex={v} readonly formNoValidate={v} contentEditable={v} ACCEPT-charset="u"></box><box {...o} noValidate={v}></box><svelte:element this={t} srcObject={v} innerHTML={v} Is="x"></svelte:element>
