{#each [1] as i}<p>{#if i}{$state.snapshot({ n: 1 })}{/if}</p>{/each}
