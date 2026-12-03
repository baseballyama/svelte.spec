<svelte:options customRenderer="./renderer.js" />

<script module>
	export const calls = [];
	export const THIS = {};
	const H = [null, function () { calls.push(1 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(2 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(3 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }];
</script>

<script>
	let hs = $state({ onpingcapture: null, onclick: H[1], onspin: null, onzapcapture: H[3] });
	const steps = [() => { hs.onpingcapture = H[2]; hs.onclick = H[1]; hs.onspin = H[1]; hs.onzapcapture = null; }, () => { hs.onpingcapture = H[1]; hs.onclick = H[3]; hs.onspin = H[3]; hs.onzapcapture = null; }];
	export function step(i) {
		steps[i]();
	}
</script>

<node onpingcapture={hs.onpingcapture} onclick={hs.onclick} {...{ onspin: hs.onspin, onzapcapture: hs.onzapcapture }}></node>
