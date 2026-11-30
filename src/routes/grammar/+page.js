import { load_clauses } from '../../lib/chapter.js';

export async function load({ data, parent }) {
	const { toc } = await parent();
	const chapter = data.chapter && toc.find((c) => c.slug === data.chapter?.slug);
	return { ...data, components: chapter ? await load_clauses(chapter) : [] };
}
