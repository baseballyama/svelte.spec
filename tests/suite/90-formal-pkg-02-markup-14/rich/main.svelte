<script>
	import Wrap from './Wrap.svelte';
	let v0 = $state.raw("x");

	export function set(i, v) {
		if (i === 0) v0 = v;
	}
</script>

<div class="e"><select><option><b>bold</b> text</option><option>plain</option><option>a {#if true}<i>{v0}</i>{/if}</option></select></div>
<div class="e"><select><button><span>open</span></button><optgroup><div><option><em>e</em></option></div><option>o</option></optgroup>{#if true}<option>q</option>{/if}</select></div>
<div class="e"><select>{#if true}<optgroup>{#if true}<legend>l</legend>{/if}<option>{v0}</option></optgroup>{/if}<option><Wrap><u>w</u></Wrap></option></select></div>
<div class="e"><select><Wrap><option><s>k</s></option></Wrap><div><p>d</p></div></select></div>
