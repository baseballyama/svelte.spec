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

<svelte:element this={'p'} {@attach att(x)}/>
<svelte:element this={'p'} { @attach att(x)}/>
<svelte:element this={'p'} {
	@attach
	att(x)
}/>
<svelte:element this={'p'} {@attach att(x) }/>
<svelte:element this={'p'} {@attach	att(o["}"])}/>
<svelte:element this={'p'} {@attach /* } */ att(x)}/>
<svelte:element this={'p'} {@attach (att(x))}/>
<svelte:element this={'p'} {@attach (node) => att(1)(node)}/>
<svelte:element this={'p'} {@attach (0, att(x))}/>
<svelte:element this={'p'} { @attach att(x) }/>
