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

<p style:color></p>
<p style:color={color}></p>
<p style:color="{color}"></p>
<p style:color='{color}'></p>
<p style:color = {color}></p>
<p style:color
	=
	"red"></p>
<p style:color=red></p>
<p style:color={
	color
}></p>
<p style:color|important={color}></p>
<p style:color|important></p>
<p style:--v={x}></p>
<p style:--v="a{x}b"></p>
<p style:--v=a{x}></p>
