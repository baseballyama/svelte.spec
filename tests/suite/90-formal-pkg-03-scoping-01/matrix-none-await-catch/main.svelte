{#await Promise.reject('error')}
	<i>pending</i>
{:then b}
	<b>{typeof b}</b>
{:catch b}
	<b>{typeof b}</b>{#if true}<b>{typeof b}</b>{/if}
{/await}
