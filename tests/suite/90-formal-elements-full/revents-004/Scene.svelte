<svelte:options customRenderer="./renderer.js" />

<script module>
	export const calls = [];
	export const THIS = {};
	const H = [null, function () { calls.push(1 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(2 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(3 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }];
</script>

<script>
	let hs = $state({ ongotpointercapture: H[1] });
	const steps = [() => { hs.ongotpointercapture = H[3]; }, () => { hs.ongotpointercapture = H[2]; }];
	export function step(i) {
		steps[i]();
	}
</script>

<node ongotpointercapture={hs.ongotpointercapture}></node>
