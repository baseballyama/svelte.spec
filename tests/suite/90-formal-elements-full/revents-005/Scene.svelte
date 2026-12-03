<svelte:options customRenderer="./renderer.js" />

<script module>
	export const calls = [];
	export const THIS = {};
	const H = [null, function () { calls.push(1 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(2 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(3 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }];
</script>

<script>
	let hs = $state({ ongotpointercapture: H[3], onclick: H[3], onzapcapture: H[1], onspin: H[3] });
	const steps = [() => { hs.ongotpointercapture = H[3]; hs.onclick = null; hs.onzapcapture = H[3]; hs.onspin = null; }, () => { hs.ongotpointercapture = H[1]; hs.onclick = null; hs.onzapcapture = H[1]; hs.onspin = null; }, () => { hs.ongotpointercapture = H[1]; hs.onclick = H[3]; hs.onzapcapture = H[1]; hs.onspin = H[2]; }, () => { hs.ongotpointercapture = H[3]; hs.onclick = H[3]; hs.onzapcapture = H[2]; hs.onspin = null; }];
	export function step(i) {
		steps[i]();
	}
</script>

<node ongotpointercapture={hs.ongotpointercapture} onclick={hs.onclick} {...{ onzapcapture: hs.onzapcapture, onspin: hs.onspin }}></node>
