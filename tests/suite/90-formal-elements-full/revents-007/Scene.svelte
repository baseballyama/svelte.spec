<svelte:options customRenderer="./renderer.js" />

<script module>
	export const calls = [];
	export const THIS = {};
	const H = [null, function () { calls.push(1 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(2 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(3 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }];
</script>

<script>
	let hs = $state({ ongotpointercapture: H[3], onpingcapture: H[1] });
	const steps = [() => { hs.ongotpointercapture = null; hs.onpingcapture = null; }, () => { hs.ongotpointercapture = H[1]; hs.onpingcapture = H[2]; }, () => { hs.ongotpointercapture = H[1]; hs.onpingcapture = H[2]; }];
	export function step(i) {
		steps[i]();
	}
</script>

<node ongotpointercapture={hs.ongotpointercapture} onpingcapture={hs.onpingcapture}></node>
