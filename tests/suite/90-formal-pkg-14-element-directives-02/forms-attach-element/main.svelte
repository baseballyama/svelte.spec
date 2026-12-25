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

<p {@attach att(x)}></p>
<p { @attach att(x)}></p>
<p {
	@attach
	att(x)
}></p>
<p {@attach att(x) }></p>
<p {@attach	att(o["}"])}></p>
<p {@attach /* } */ att(x)}></p>
<p {@attach (att(x))}></p>
<p {@attach (node) => att(1)(node)}></p>
<p {@attach (0, att(x))}></p>
<p { @attach att(x) }></p>
