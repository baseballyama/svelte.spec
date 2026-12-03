<script>
	let props = $state({ ONCLICK: 'void 0', OnInput: 'x', onmouseover: 'y', id: 'a' });
</script>

<button {...props}>click</button>
<svg {...props}></svg>
<math {...props}></math>
<my-element {...props}></my-element>
