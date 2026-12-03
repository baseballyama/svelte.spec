<script lang="ts">
	let tick = $state(0);
	const obj = { n: 1 };
	const fn = () => {};
	const nan = NaN;
	function act(node: Element, value: unknown) {
		const label = node.nodeName;
		return {
			update(v: unknown) {
				console.log('update', label, v === obj ? 'obj' : v === fn ? 'fn' : String(v));
			}
		};
	}
</script>

<button onclick={() => tick++}>tick</button>
<div use:act={(tick, obj)}></div>
<span use:act={(tick, fn)}></span>
<p use:act={(tick, nan)}></p>
<i use:act={(tick, 'x')}></i>
