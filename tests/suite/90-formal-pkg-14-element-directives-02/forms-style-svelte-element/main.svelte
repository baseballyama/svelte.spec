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

<svelte:element this={'p'} style:color/>
<svelte:element this={'p'} style:color={color}/>
<svelte:element this={'p'} style:color="{color}"/>
<svelte:element this={'p'} style:color='{color}'/>
<svelte:element this={'p'} style:color = {color}/>
<svelte:element this={'p'} style:color
	=
	"red"/>
<svelte:element this={'p'} style:color=red/>
<svelte:element this={'p'} style:color={
	color
}/>
<svelte:element this={'p'} style:color|important={color}/>
<svelte:element this={'p'} style:color|important/>
<svelte:element this={'p'} style:--v={x}/>
<svelte:element this={'p'} style:--v="a{x}b"/>
<svelte:element this={'p'} style:--v=a{x}/>
