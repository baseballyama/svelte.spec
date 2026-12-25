<script>
	const x = 'p';
	const y = false;
	const on = true;
	const o = { k: 'q', '}': 'r' };
	const color = 'red';
	/** @param {Element} node @param {any} [v] */
	function act(node, v) {
		node.setAttribute('data-use', `${arguments.length}:${v}`);
	}
	const ns = { act };
	/** @param {any} v @returns {(node: Element) => void} */
	const att = (v) => (node) => node.setAttribute('data-attach', String(v));
</script>

<p use:act></p>
<p use:act={x}></p>
<p use:act="{x}"></p>
<p use:act='{x}'></p>
<p use:act = {x}></p>
<p use:act
	=
	"{ x }"></p>
<p use:act={
	x
}></p>
<p use:act={/* } */ o.k}></p>
<p use:act={o['}']}></p>
<p use:act="{o["}"]}"></p>
<p use:ns.act={x}></p>
<p use:act|a|b={x}></p>
<p use:act|a></p>
<p use:act={(1, 2)}></p>
<p use:act = { x }></p>
