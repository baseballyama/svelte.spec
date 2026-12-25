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

<svelte:element this={'p'} use:act/>
<svelte:element this={'p'} use:act={x}/>
<svelte:element this={'p'} use:act="{x}"/>
<svelte:element this={'p'} use:act='{x}'/>
<svelte:element this={'p'} use:act = {x}/>
<svelte:element this={'p'} use:act
	=
	"{ x }"/>
<svelte:element this={'p'} use:act={
	x
}/>
<svelte:element this={'p'} use:act={/* } */ o.k}/>
<svelte:element this={'p'} use:act={o['}']}/>
<svelte:element this={'p'} use:act="{o["}"]}"/>
<svelte:element this={'p'} use:ns.act={x}/>
<svelte:element this={'p'} use:act|a|b={x}/>
<svelte:element this={'p'} use:act|a/>
<svelte:element this={'p'} use:act={(1, 2)}/>
<svelte:element this={'p'} use:act = { x }/>
