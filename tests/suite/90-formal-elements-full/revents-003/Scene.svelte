<svelte:options customRenderer="./renderer.js" />

<script module>
	export const calls = [];
	export const THIS = {};
	const H = [null, function () { calls.push(1 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(2 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(3 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }];
</script>

<script>
	let hs = $state({ onpingcapture: H[2], onclick: H[1], onzapcapture: H[1], onspin: H[3] });
	const steps = [() => { hs.onpingcapture = H[1]; hs.onclick = H[2]; hs.onzapcapture = H[3]; hs.onspin = H[3]; }, () => { hs.onpingcapture = H[2]; hs.onclick = H[2]; hs.onzapcapture = H[3]; hs.onspin = H[3]; }];
	export function step(i) {
		steps[i]();
	}
</script>

<node onpingcapture={hs.onpingcapture} onclick={hs.onclick} {...{ onzapcapture: hs.onzapcapture, onspin: hs.onspin }}></node>
