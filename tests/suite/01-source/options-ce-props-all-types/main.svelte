<svelte:options
	customElement={{
		props: {
			a: { type: "String" },
			b: { type: "Number" },
			c: { type: "Boolean", reflect: false },
			d: { type: "Array" },
			e: { type: "Object", attribute: "" }
		}
	}}
/>

<p>a</p>
