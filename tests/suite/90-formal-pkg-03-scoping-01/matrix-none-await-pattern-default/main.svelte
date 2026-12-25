{#await { v: 'value' } then { v: b, w = typeof b }}
	<i>{typeof b}</i><i>{w}</i>
{/await}
