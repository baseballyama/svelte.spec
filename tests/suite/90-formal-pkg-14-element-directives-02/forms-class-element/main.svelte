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

<p class:on></p>
<p class:a={x}></p>
<p class:a="{x}"></p>
<p class:a='{x}'></p>
<p class:a = {x}></p>
<p class:a
	=
	'{ x }'></p>
<p class:a={
	x
}></p>
<p class:a={y}></p>
<p class:a="{y}"></p>
<p class:a={/* } */ x}></p>
<p class:on|m></p>
<p class:a|m|n={x}></p>
<p class:a:b={x}></p>
<p class:a-b.c={x}></p>
<p class:a = "{ x }"></p>
