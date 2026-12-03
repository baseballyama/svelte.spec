<svelte:options customRenderer="./renderer.js" />

<script module>
	export const calls = [];
	export const THIS = {};
	const H = [null, function () { calls.push(1 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(2 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }, function () { calls.push(3 + ':' + (this === THIS) + ':' + [...arguments].join('/')); }];
</script>

<script>
	let hs = $state({ onclick: null });
	const steps = [() => { hs.onclick = null; }, () => { hs.onclick = H[1]; }, () => { hs.onclick = H[1]; }, () => { hs.onclick = null; }];
	export function step(i) {
		steps[i]();
	}
</script>

<node onclick={hs.onclick}></node>
