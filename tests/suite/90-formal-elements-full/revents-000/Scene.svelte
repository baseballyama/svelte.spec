<svelte:options customRenderer="./renderer.js" />

<script module>
	export const calls = [];
	export const THIS = {};
	const H = [null, function () { calls.push(1 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(2 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(3 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }];
</script>

<script>
	let hs = $state({ ongotpointercapture: H[3], onFooBar: null, onzapcapture: H[1], onspin: H[2] });
	const steps = [() => { hs.ongotpointercapture = null; hs.onFooBar = H[3]; hs.onzapcapture = H[1]; hs.onspin = H[3]; }, () => { hs.ongotpointercapture = H[3]; hs.onFooBar = H[3]; hs.onzapcapture = null; hs.onspin = H[1]; }, () => { hs.ongotpointercapture = H[2]; hs.onFooBar = H[2]; hs.onzapcapture = H[3]; hs.onspin = null; }];
	export function step(i) {
		steps[i]();
	}
</script>

<node ongotpointercapture={hs.ongotpointercapture} onFooBar={hs.onFooBar} {...{ onzapcapture: hs.onzapcapture, onspin: hs.onspin }}></node>
