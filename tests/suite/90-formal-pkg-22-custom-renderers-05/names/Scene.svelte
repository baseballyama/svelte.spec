<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let k = $derived(state.k);
	let v = $derived(state.v);
</script>
<box onclick={k} onclickcapture={h} onClick={k} onFooCapture={h} onfoocapture={k} ongotpointercapture={h} ongotpointercapturecapture={k} onlostpointercapture={h} onlostpointercapturecapture={k} onGotpointercapture={h} on={k} oncapture={h} oncapturecapture={k} onmy-event={h} ontouchstart={k} ontouchmovecapture={h} onpointerdown={k} onload={h}></box><video onclick="{h}" onplay={k} Onx={v} on1="{v ? h : k}"></video><textarea oninput={h}></textarea>
