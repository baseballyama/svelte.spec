{#await Promise.reject('error')}
	<i>{typeof b}</i>
{:then b}
	<b>{typeof b}</b>
{:catch e}
	<b>{e}</b><b>{typeof b}</b>
{/await}
<i>{typeof b}</i>
