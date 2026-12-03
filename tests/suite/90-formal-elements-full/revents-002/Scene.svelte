<svelte:options customRenderer="./renderer.js" />

<script module>
	export const calls = [];
	export const THIS = {};
	const H = [null, function () { calls.push(1 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(2 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(3 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }];
</script>

<script>
	let hs = $state({ onclick: H[3], onpingcapture: H[2], onspin: H[3], onzapcapture: H[3] });
	const steps = [() => { hs.onclick = H[3]; hs.onpingcapture = H[1]; hs.onspin = H[1]; hs.onzapcapture = H[2]; }, () => { hs.onclick = H[3]; hs.onpingcapture = H[1]; hs.onspin = H[3]; hs.onzapcapture = H[2]; }, () => { hs.onclick = null; hs.onpingcapture = H[2]; hs.onspin = H[1]; hs.onzapcapture = H[1]; }, () => { hs.onclick = H[1]; hs.onpingcapture = H[1]; hs.onspin = H[3]; hs.onzapcapture = null; }];
	export function step(i) {
		steps[i]();
	}
</script>

<node onclick={hs.onclick} onpingcapture={hs.onpingcapture} {...{ onspin: hs.onspin, onzapcapture: hs.onzapcapture }}></node>
