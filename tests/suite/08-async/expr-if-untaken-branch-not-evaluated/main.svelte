{#if await Promise.resolve(true)}
	{await Promise.resolve('yes')}
{:else}
	{await Promise.reject(new Error('no'))}
{/if}
{#if await Promise.resolve(false)}
	{await Promise.reject(new Error('no'))}
{:else}
	{await Promise.resolve('also')}
{/if}
