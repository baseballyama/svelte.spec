{#await Promise.resolve('value')}
	<i>{typeof b}</i>
{:then b}
	<b>{typeof b}</b>
{/await}
<i>{typeof b}</i>
