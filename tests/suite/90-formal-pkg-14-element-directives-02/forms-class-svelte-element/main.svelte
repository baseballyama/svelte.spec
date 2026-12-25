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

<svelte:element this={'p'} class:on/>
<svelte:element this={'p'} class:a={x}/>
<svelte:element this={'p'} class:a="{x}"/>
<svelte:element this={'p'} class:a='{x}'/>
<svelte:element this={'p'} class:a = {x}/>
<svelte:element this={'p'} class:a
	=
	'{ x }'/>
<svelte:element this={'p'} class:a={
	x
}/>
<svelte:element this={'p'} class:a={y}/>
<svelte:element this={'p'} class:a="{y}"/>
<svelte:element this={'p'} class:a={/* } */ x}/>
<svelte:element this={'p'} class:on|m/>
<svelte:element this={'p'} class:a|m|n={x}/>
<svelte:element this={'p'} class:a:b={x}/>
<svelte:element this={'p'} class:a-b.c={x}/>
<svelte:element this={'p'} class:a = "{ x }"/>
