<svelte:options
	customElement={{
		tag: 'my-element',
		shadow: { mode: 'open' },
		props: { count: { type: 'Number', reflect: true, attribute: 'data-count' } },
		extend: (C) => C,
		other: 1
	}}
/>

<p>a</p>
