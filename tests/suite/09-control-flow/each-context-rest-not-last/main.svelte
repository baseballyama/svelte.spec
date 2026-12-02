{#each entries as { animal, features: { ...rest, eyes } } }<p>{animal}{eyes}</p>{/each}
